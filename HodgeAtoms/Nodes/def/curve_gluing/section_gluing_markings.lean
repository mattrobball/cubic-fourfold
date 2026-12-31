module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_over

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The `m + n` markings of the family glued along the last markings: the first `m` markings of
`P` followed by the first `n` markings of `Q`, each composed with the inclusion of its piece. -/
@[blueprint "section_gluing_markings"]
def sectionGluingMarkings {S : Scheme.{u}} {m n : ℕ} (P : PointedPrestableFamily S (m + 1))
    (Q : PointedPrestableFamily S (n + 1)) : Fin (m + n) → (S ⟶ (sectionGluingOver P Q).left) :=
  haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  Fin.append (fun k : Fin m => P.marking k.castSucc ≫ pushout.inl _ _)
    (fun k : Fin n => Q.marking k.castSucc ≫ pushout.inr _ _)

/-- Each glued marking is a section of the glued family over `S`. -/
theorem sectionGluingMarkings_comp {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1))
    (k : Fin (m + n)) : sectionGluingMarkings P Q k ≫ (sectionGluingOver P Q).hom = 𝟙 S := by
  haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp [sectionGluingMarkings, sectionGluingOver]
  · simp [sectionGluingMarkings, sectionGluingOver]

end HodgeAtoms
