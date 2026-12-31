module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.closed_immersion_pushout
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For an `(m+1)`-pointed and an `(n+1)`-pointed prestable family over the same base `S`, the
family obtained by gluing their total spaces along the last marking of each: the pushout of
`P.total ← S → Q.total` along the two last markings, as a scheme over `S` through the two
structure morphisms. -/
@[blueprint "section_gluing_over"]
def sectionGluingOver {S : Scheme.{u}} {m n : ℕ} (P : PointedPrestableFamily S (m + 1))
    (Q : PointedPrestableFamily S (n + 1)) : Over S :=
  haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  Over.mk (pushout.desc (f := P.marking (Fin.last m)) (g := Q.marking (Fin.last n))
    P.toBase Q.toBase (by simp))

end HodgeAtoms
