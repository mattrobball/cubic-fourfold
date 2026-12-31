module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Glue.Trivial
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.RestrictIso

/-!
# The normalized blow-up is an isomorphism outside the support of the ideal
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

universe u

/-- The normalized blow-up of a normal integral scheme is an isomorphism over every open set that
does not meet the support of the ideal. -/
theorem IsNormalizedBlowUp.isIso_restrict {X X' : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] {I : X.IdealSheafData} {f : X' ⟶ X}
    (hf : IsNormalizedBlowUp I f) (U : X.Opens) (hU : ∀ x ∈ U, x ∉ I.support) :
    IsIso (f ∣_ U) := by
  have hblow := hf.isIntegral_blowUp
  obtain ⟨hint, hcl, ν, hν, hbir, hfac⟩ := (isNormalizedBlowUp_iff I f).mp hf
  suffices h : IsIso (f ∣_ I.support.compl) from
    Stacks.RestrictIso.isIso_morphismRestrict_of_le _ (fun x hx => hU x hx) h
  have hπ : IsIso (I.blowUpπ ∣_ I.support.compl) :=
    Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  rw [← hfac, morphismRestrict_comp]
  let W := I.blowUpπ ⁻¹ᵁ I.support.compl
  have hWn : Stacks.AlgebraicGeometry.IsNormal W.toScheme := by
    have h1 : TauCeti.AlgebraicGeometry.IsNormalScheme W.toScheme :=
      TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion
        ((I.blowUpπ ∣_ I.support.compl) ≫ Scheme.Opens.ι I.support.compl)
    exact ⟨h1.isDomain_stalk, h1.isIntegrallyClosed_stalk⟩
  have h2 : IsIso (ν ∣_ W) := by
    rcases isEmpty_or_nonempty W.toScheme with hW | hW
    · have : IsEmpty (ν ⁻¹ᵁ W).toScheme := ⟨fun x => hW.false ((ν ∣_ W) x)⟩
      exact isIso_of_isEmpty _
    · have : AlgebraicGeometry.IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
      have hb := hbir.morphismRestrict W
      have : Nonempty (ν ⁻¹ᵁ W).toScheme := by
        have h3 := Stacks.AlgebraicGeometry.IsBirational.isDominant hb
        exact h3.denseRange.nonempty
      have : AlgebraicGeometry.IsIntegral (ν ⁻¹ᵁ W).toScheme :=
        isIntegral_of_isOpenImmersion (ν ⁻¹ᵁ W).ι
      exact Stacks.AlgebraicGeometry.isIso_of_isIntegralHom_of_isBirational_of_isNormal _ hb
  exact IsIso.comp_isIso' h2 hπ

end HodgeAtoms
