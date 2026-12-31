module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_markings_smooth

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The `(m+n)`-pointed prestable family over `S` obtained by gluing an `(m+1)`-pointed family `P`
and an `(n+1)`-pointed family `Q` along their last markings (the clutching of `P` and `Q`). -/
@[blueprint "section_gluing_family"]
def sectionGluingFamily {S : Scheme.{u}} {m n : ℕ} (P : PointedPrestableFamily S (m + 1))
    (Q : PointedPrestableFamily S (n + 1)) : PointedPrestableFamily S (m + n) :=
  haveI := private_decl% (sectionGluing_prestable P Q)
  { total := (sectionGluingOver P Q).left
    toBase := (sectionGluingOver P Q).hom
    marking := sectionGluingMarkings P Q
    marking_comp_toBase := private sectionGluingMarkings_comp P Q
    pairwise_disjoint_range := (sectionGluingMarkings_smooth P Q).1
    range_marking_subset_smoothLocus := (sectionGluingMarkings_smooth P Q).2 }

end HodgeAtoms
