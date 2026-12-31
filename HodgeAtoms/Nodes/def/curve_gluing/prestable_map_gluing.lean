module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_family
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Gluing two prestable maps `F` (with `m + 1` markings) and `G` (with `n + 1` markings) to the
same target `V` over `S`, whose evaluations at their last markings agree: the source curve is the
family glued along the two last markings, and the map is induced on the pushout by the two maps. -/
@[blueprint "prestable_map_gluing"]
def prestableMapGluing {V S : Scheme.{u}} {q : V ⟶ S} {m n : ℕ} (F : PrestableMap q (m + 1))
    (G : PrestableMap q (n + 1)) (h : F.ev (Fin.last m) = G.ev (Fin.last n)) :
    PrestableMap q (m + n) :=
  haveI := hasPushout_of_isClosedImmersion (F.curve.marking (Fin.last m))
    (G.curve.marking (Fin.last n))
  { curve := sectionGluingFamily F.curve G.curve
    map := pushout.desc F.map G.map (by simpa only [PrestableMap.marking_comp_map] using h)
    w := by
      apply pushout.hom_ext
      · simp [sectionGluingFamily, sectionGluingOver]
      · simp [sectionGluingFamily, sectionGluingOver] }

end HodgeAtoms
