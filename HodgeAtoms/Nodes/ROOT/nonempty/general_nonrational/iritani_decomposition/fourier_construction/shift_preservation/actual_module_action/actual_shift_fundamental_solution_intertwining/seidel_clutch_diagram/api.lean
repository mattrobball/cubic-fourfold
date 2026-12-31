module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.prestable_map_gluing
import all HodgeAtoms.Nodes.«def».curve_gluing.prestable_map_gluing
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_pushout

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Both inclusion triangles of the binary pushout commute over the base and target. -/
@[blueprint "HodgeAtoms.seidelClutchDiagram"]
theorem seidelClutchDiagram {S V : Scheme.{0}} {q : V ⟶ S} {m n : ℕ}
    (F : PrestableMap q (m+1)) (G : PrestableMap q (n+1))
    (h : F.ev (Fin.last m) = G.ev (Fin.last n)) :
    let H := prestableMapGluing F G h
    ∃ (a : F.curve.total ⟶ H.curve.total) (b : G.curve.total ⟶ H.curve.total),
      IsPushout (F.curve.marking (Fin.last m)) (G.curve.marking (Fin.last n)) a b ∧
      a ≫ H.curve.toBase = F.curve.toBase ∧ b ≫ H.curve.toBase = G.curve.toBase ∧
      a ≫ H.map = F.map ∧ b ≫ H.map = G.map := by
  have := hasPushout_of_isClosedImmersion (F.curve.marking (Fin.last m))
    (G.curve.marking (Fin.last n))
  refine ⟨_, _, (sectionGluing_pushout F.curve G.curve).1, ?_, ?_, ?_, ?_⟩
  · simp [prestableMapGluing, sectionGluingFamily, sectionGluingOver]
  · simp [prestableMapGluing, sectionGluingFamily, sectionGluingOver]
  · exact pushout.inl_desc F.map G.map
      ((F.marking_comp_map (Fin.last m)).trans (h.trans (G.marking_comp_map _).symm))
  · exact pushout.inr_desc F.map G.map
      ((F.marking_comp_map (Fin.last m)).trans (h.trans (G.marking_comp_map _).symm))

end HodgeAtoms
