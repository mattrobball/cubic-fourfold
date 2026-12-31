module

public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_markings
import all HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_markings

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The first `m` markings of the glued family are the first `m` markings of `P`. -/
theorem sectionGluingMarkings_castAdd {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1)) (k : Fin m) :
    haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
    sectionGluingMarkings P Q (Fin.castAdd n k) = P.marking k.castSucc ≫ pushout.inl _ _ := by
  exact Fin.append_left _ _ k

/-- The last `n` markings of the glued family are the first `n` markings of `Q`. -/
theorem sectionGluingMarkings_natAdd {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1)) (k : Fin n) :
    haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
    sectionGluingMarkings P Q (Fin.natAdd m k) = Q.marking k.castSucc ≫ pushout.inr _ _ := by
  exact Fin.append_right _ _ k

end HodgeAtoms
