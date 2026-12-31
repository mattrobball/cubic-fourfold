module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_family
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The family glued along the last markings is the pushout of its two pieces along the two
markings, the inclusions of the pieces are closed immersions, and the nodal section (the common
image of the two last markings) is a section of the glued family. The pushout exists and its
inclusions are closed immersions by Stacks Project Tag 0B7M (Lemma 37.67.8). -/
@[blueprint "section_gluing_pushout"]
theorem sectionGluing_pushout {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1)) :
    haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
    IsPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n))
        (pushout.inl _ _ : P.total ⟶ (sectionGluingFamily P Q).total)
        (pushout.inr _ _ : Q.total ⟶ (sectionGluingFamily P Q).total) ∧
      IsClosedImmersion (pushout.inl _ _ : P.total ⟶ (sectionGluingFamily P Q).total) ∧
      IsClosedImmersion (pushout.inr _ _ : Q.total ⟶ (sectionGluingFamily P Q).total) ∧
      (P.marking (Fin.last m) ≫ pushout.inl _ _) ≫ (sectionGluingFamily P Q).toBase = 𝟙 S := by
  have := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  refine ⟨IsPushout.of_hasPushout _ _, ?_, ?_, ?_⟩
  · exact Stacks.AlgebraicGeometry.pushout_inl_isClosedImmersion _ _
  · exact Stacks.AlgebraicGeometry.pushout_inr_isClosedImmersion _ _
  · simp [sectionGluingFamily, sectionGluingOver]

end HodgeAtoms
