module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_ideal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal
import Hironaka.Scheme.IdealSheaf.StalkLe
import Mathlib.AlgebraicGeometry.Noetherian

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [_root_.IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The weight ideal is coherent and is the greatest equivariant ideal with the
specified upper bounds at the closed orbits. -/
@[blueprint "torific_weight_ideal_properties"]
theorem torificWeightIdeal_properties {B : Scheme} (b : B ⟶ 𝐒) [LocallyOfFiniteType b]
    [ModObj 𝐆 (Over.mk b)] (c : ℤ) :
    let Fstar : Set B :=
      ⋃ (q : closedPoints B) (_ : ¬ IsClosed (Set.range (ClosedPointAction.orbit b q).left)),
        Set.range (ClosedPointAction.orbit b q).left
    SheafOfModules.IsCoherent (torificWeightIdeal b c).toModules ∧
    IsGreatest {I : B.IdealSheafData |
      I.comap (γ[𝐆, Over.mk b]).left = I.comap (snd 𝐆 (Over.mk b)).left ∧
      ∀ p : closedPoints B, p.val ∉ Fstar →
        (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal I) p.val ≤ torificStalkCharacterIdeal b p c} (torificWeightIdeal b c) := by
  intro Fstar
  letI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian b
  refine ⟨(finite_type_ideal (torificWeightIdeal b c)).1, ?_⟩
  let C := {I : B.IdealSheafData //
    I.comap (γ[𝐆, Over.mk b]).left = I.comap (snd 𝐆 (Over.mk b)).left ∧
    ∀ p : closedPoints B, p.val ∉ Fstar →
      (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal I) p.val ≤ torificStalkCharacterIdeal b p c}
  have hsum : torificWeightIdeal b c = ⨆ J : C, J.val := torificWeightIdeal_eq_iSup b c
  rw [hsum]
  constructor
  · constructor
    · calc
        (⨆ J : C, J.val).comap (γ[𝐆, Over.mk b]).left =
            ⨆ J : C, J.val.comap (γ[𝐆, Over.mk b]).left :=
          (Scheme.IdealSheafData.map_gc _).l_iSup
        _ = ⨆ J : C, J.val.comap (snd 𝐆 (Over.mk b)).left :=
          iSup_congr fun J => J.property.1
        _ = (⨆ J : C, J.val).comap (snd 𝐆 (Over.mk b)).left :=
          (Scheme.IdealSheafData.map_gc _).l_iSup.symm
    · intro p hp
      rw [Scheme.IdealSheafData.stalkIdeal_iSup]
      exact iSup_le fun J => J.property.2 p hp
  · intro I hI
    exact le_iSup (fun J : C => J.val) (⟨I, hI⟩ : C)

end HodgeAtoms
