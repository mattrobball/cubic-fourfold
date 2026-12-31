module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_family
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_normalization_sequence.pushout_sections
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The normalization sequence of the clutching `C` of `P` and `Q`: on every open `U` of `C`, a
function on `U` is the same as a pair of functions on the two branches `U ∩ P`, `U ∩ Q` whose
restrictions to the node section agree, i.e. `0 → O_C → ν_*(O_P ⊕ O_Q) → x_*O_S` is exact. -/
@[blueprint "section_gluing_normalization_sequence"]
theorem sectionGluing_normalizationSequence {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1))
    (U : (sectionGluingFamily P Q).total.Opens) :
    haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
    let inl : P.total ⟶ (sectionGluingFamily P Q).total := pushout.inl _ _
    let inr : Q.total ⟶ (sectionGluingFamily P Q).total := pushout.inr _ _
    ∀ h : P.marking (Fin.last m) ⁻¹ᵁ (inl ⁻¹ᵁ U) = Q.marking (Fin.last n) ⁻¹ᵁ (inr ⁻¹ᵁ U),
      IsPullback (inl.app U) (inr.app U) ((P.marking (Fin.last m)).app (inl ⁻¹ᵁ U))
        ((Q.marking (Fin.last n)).app (inr ⁻¹ᵁ U) ≫ S.presheaf.map (eqToHom h).op) := by
  intro inl inr h
  have := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  have hinl : IsClosedImmersion inl := Stacks.AlgebraicGeometry.pushout_inl_isClosedImmersion _ _
  exact isPullback_app_of_isPushout (a := inl) (b := inr) (IsPushout.of_hasPushout _ _) U h

end HodgeAtoms
